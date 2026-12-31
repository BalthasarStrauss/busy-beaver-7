(* SBC7_10104.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10104) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10104_00 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD---_1RE1RG_1LA1LG_0RD0RF_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_10104_01 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_0LG---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0RG---_0RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10104_02 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_0RG---_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0LG---_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10104_03 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_0RG---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0LG---_0RB0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10104_04 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LA_1LE0RE_0LB1RC_0RG---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RA_1RE0LE_0RB1LC_0LG---_0RE0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10104_05 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LA_1LE1RC_0LB0RF_0RE0LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RA_1RE1LC_0RB0LF_0LE0RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10104_06 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LG_1LE0RF_0RA0RC_0LB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RG_1RE0LF_0LA0LC_0RB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10104_07 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LG_1LE0RF_0RA1RC_0LB1LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RG_1RE0LF_0LA1LC_0RB1RC_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10104_08 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LG_1LE1LB_0RA0RC_0LB---_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RG_1RE1RB_0LA0LC_0RB---_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10104_09 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0LG_1LE1RC_0RA0RC_0LB---_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0RG_1RE1LC_0LA0LC_0RB---_0RF0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=01 qR=00 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10104_10 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RA_1LE0RE_0LB1RC_0LF0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1RD_0LD0LA_1RE0LE_0RB1LC_0RF0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G D [0;1] [0;0] [0;1] [0;0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_10104_11 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RB_1LE0RG_0LF---_1RB0LA_1RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_10104_12 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RC_0RE0LG_1LF1RA_0LG---_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_10104_13 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RC_0RE0LG_1LF1RA_1LC---_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_10104_14 : ~halts (TM_from_str "1RB1LF_1RC1LD_0RD0RC_0RE0LG_1LF1RA_1RB---_0LB0LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

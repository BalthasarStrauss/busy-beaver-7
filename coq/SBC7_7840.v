(* SBC7_7840.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7840) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7840_00 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0RC_1RE1RG_0LB---_0LB1RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7840_01 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0RC_1RE1RG_1LF---_0LB0RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7840_02 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0RC_1RE1RG_1LF---_0LB1RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7840_03 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0RC_1RE1RG_1RF---_0LB0RG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7840_04 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0RC_1RE1RG_1RF---_0LB1RG_1RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7840_05 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD1LF_1LE1RC_0LB---_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD1RF_1RE1LC_0RB---_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7840_06 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD1RE_1LE1RC_0LB---_0LG0RA_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD1LE_1RE1LC_0RB---_0RG0LA_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_7840_07 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD---_1RF0LE_1LA0RD_0RG0LD_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD---_1LF0RE_1RA0LD_0LG0RD_0RE1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_7840_08 : ~halts (TM_from_str "1RB1LC_1RC1LF_1LD0LB_1LF0RE_0LA0RD_0LG1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1RF_1RD0RB_1RF0LE_0RA0LD_0RG1LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7840_09 : ~halts (TM_from_str "1RB1LC_1RC1LG_0RD0RC_1RE1RF_1LD---_1RA0LB_0LB1RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_7840_10 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0LG_1LF0RE_0LA0RD_1LE1RB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LA_1RD0RG_1RF0LE_0RA0LD_1RE1LB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=100111 d1=111111 d1a=11111 *)
Lemma sbc7_7840_11 : ~halts (TM_from_str "1RB1LC_1RC1RA_1LD0RF_1LE1LD_1LF---_1RG0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LA_1RD0LF_1RE1RD_1RF---_1LG0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G D F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7840_12 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0RF_0LE0LE_0LC1LA_0RG0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7840_13 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0RF_0LE0LE_0LG1LA_0RA0LD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_7840_14 : ~halts (TM_from_str "1RB1LC_1RC1RA_1RD0RF_0LE0LE_1LC1LA_0RG0LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

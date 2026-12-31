(* SBC7_10024.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10024) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10024_00 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE0LD_1LC0LD_---0RF_1RB0RE_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10024_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE0RD_1LF0RB_---1RD_1LA0LA_0LB1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=11 *)
Lemma sbc7_10024_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RG0LD_1RE---_0LA0RB_1RE0LB_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LG_1LG0RD_1LE---_0RA0LB_1LE0RB_1LE1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10024_03 : ~halts (TM_from_str "1RB1LF_1LC1LA_0LD0LC_0RE0LB_1LF---_1RG0RD_1LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0RD0RC_0LE0RB_1RF---_1LG0LD_1RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10024_04 : ~halts (TM_from_str "1RB1LF_1LC1LA_0LE1LD_1LB---_0RA0RG_1RE0LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0RE1RD_1RB---_0LA0LG_1LE0RB_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10024_05 : ~halts (TM_from_str "1RB1LF_1LC1LA_0LE1LD_1LB0LG_0RA0RD_1RE0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0RE1RD_1RB0RG_0LA0LD_1LE0RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10024_06 : ~halts (TM_from_str "1RB1LF_1LC1LA_0RD0RD_1LF1RE_0RC0RG_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0LD0LD_1RF1LE_0LC0LG_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10024_07 : ~halts (TM_from_str "1RB1LF_1LC1LA_0RD0RD_1LF1RE_0RC1LC_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0LD0LD_1RF1LE_0LC1RC_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10024_08 : ~halts (TM_from_str "1RB1LF_1LC1LA_0RD0RD_1LF1RE_0RC1LE_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0LD0LD_1RF1LE_0LC1RE_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10024_09 : ~halts (TM_from_str "1RB1LF_1LC1LA_0RE0LD_0RC0RG_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0LE0RD_0LC0LG_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10024_10 : ~halts (TM_from_str "1RB1LF_1LC1LA_0RE0LD_0RC1LC_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0LE0RD_0LC1RC_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10024_11 : ~halts (TM_from_str "1RB1LF_1LC1LA_0RE0LD_0RC1LD_1LF1RD_0LG---_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_0LE0RD_0LC1RD_1RF1LD_0RG---_0RB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10024_12 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LA0LD_0LE---_1RF0LB_1LE0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1RA0RD_0RE---_1LF0RB_1RE0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10024_13 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LE1LD_1LB---_0RA0RG_1RE0LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1RE1RD_1RB---_0LA0LG_1LE0RB_1RB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_10024_14 : ~halts (TM_from_str "1RB1LF_1LC1LA_1LE1LD_1LB0LG_0RA0RD_1RE0LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC1RA_1RE1RD_1RB0RG_0LA0LD_1LE0RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

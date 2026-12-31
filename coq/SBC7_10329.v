(* SBC7_10329.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10329) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_10329_00 : ~halts (TM_from_str "1RB1LG_1LB0RC_1LE0RD_1LA1RB_1LF1RB_1LD1LF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB0LC_1RE0LD_1RA1LB_1RF1LB_1RD1RF_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_10329_01 : ~halts (TM_from_str "1RB1LG_1LB0RC_1RB1RD_1RE0LA_1LF0RB_1LD1LD_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_10329_02 : ~halts (TM_from_str "1RB1LG_1LB1LC_0LD0RA_1LE---_1LF0RF_0RA0LC_1RG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_0RD0LA_1RE---_1RF0LF_0LA0RC_1LG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10329_03 : ~halts (TM_from_str "1RB1LG_1LB1LC_0RD0LF_0LE1RD_1LA0RF_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_0LD0RF_0RE1LD_1RA0LF_1LC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_10329_04 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD0RA_0LE1LF_1RF0RC_1LA---_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD0LA_0RE1RF_1LF0LC_1RA---_1LE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10329_05 : ~halts (TM_from_str "1RB1LG_1LB1LC_1RD1RG_1RF0LE_---1LD_0RA1LF_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10329_06 : ~halts (TM_from_str "1RB1LG_1LB1RC_---0LD_0LA1RE_0RF0LC_1LD0RD_1LD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_---0RD_0RA1LE_0LF0RC_1RD0LD_1RD1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10329_07 : ~halts (TM_from_str "1RB1LG_1LB1RC_---0LD_1LF1RE_0RD0LF_0LA0RA_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_---0RD_1RF1LE_0LD0RF_0RA0LA_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10329_08 : ~halts (TM_from_str "1RB1LG_1LB1RC_---0LD_1LF1RE_0RD0LF_0LA0RA_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_---0RD_1RF1LE_0LD0RF_0RA0LA_0RE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10329_09 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LF0RD_0RE0LE_1LC0RF_0LA0RF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_0RF0LD_0LE0RE_1RC0LF_0RA0LF_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_10329_10 : ~halts (TM_from_str "1RB1LG_1LB1RC_0LF0RD_0RE0LE_1LC0RF_0LA1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RB1LC_0RF0LD_0LE0RE_1RC0LF_0RA1RD_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10329_11 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RD0RB_1RE1RA_0RF0LA_0LG---_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10329_12 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RD0RB_1RE1RA_0RF0LA_1LD---_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10329_13 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RD0RB_1RE1RA_0RF0LG_0LG---_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_10329_14 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RD0RB_1RE1RA_0RF0RF_0LG---_0LA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

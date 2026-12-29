(* SBC7_7209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_7209_00 : ~halts (TM_from_str "1RB1LB_0LC---_1LG1RD_0LD0RE_1RF0RA_1LA0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RG1LD_0RD0LE_1LF0LA_1RA0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7209_01 : ~halts (TM_from_str "1RB1LB_0LC---_1LG1RD_0LD0RE_1RF0RA_1LG0RC_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1RG1LD_0RD0LE_1LF0LA_1RG0LC_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7209_02 : ~halts (TM_from_str "1RB1LB_0LC---_1RD0LD_0RE0LF_1LF1RC_0RA0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_7209_03 : ~halts (TM_from_str "1RB1LB_0LC---_1RE0LD_0LE0LA_1LC0LF_1RG0RF_1RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1LE0RD_0RE0RA_1RC0RF_1LG0LF_1LC1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D C (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=100111 d1a=1 *)
Lemma sbc7_7209_04 : ~halts (TM_from_str "1RB1LB_0LC---_1RE0LD_1RE1LC_1RF0LA_0RG0RE_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;0;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7209_05 : ~halts (TM_from_str "1RB1LB_0LC---_1RE1LD_0RA0LC_1LF1RG_1RE1LF_1RD0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7209_06 : ~halts (TM_from_str "1RB1LB_0LC---_1RE1LD_0RA0RG_0RF0LD_1LB1RC_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7209_07 : ~halts (TM_from_str "1RB1LB_0LC---_1RE1LD_0RA0RG_0RF0LD_1LD1RC_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7209_08 : ~halts (TM_from_str "1RB1LB_0LC---_1RE1LD_0RA0RG_0RF0LD_1LD1RC_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7209_09 : ~halts (TM_from_str "1RB1LB_0LC---_1RF1LD_1LE1RF_0RA0RF_0RD0LG_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC---_1LF1RD_1RE1LF_0LA0LF_0LD0RG_0RB0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7209_10 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RE1LD_0RA0LD_0RF0RG_1LD1RC_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7209_11 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RG0RD_0LE---_1LF1RC_0RA0LF_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7209_12 : ~halts (TM_from_str "1RB1LB_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG0LA_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7209_13 : ~halts (TM_from_str "1RB1LB_0LC0LB_1RF1LD_1LE0RG_0RA0LE_0RD---_0LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RB_1LF1RD_1RE0LG_0LA0RE_0LD---_0RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7209_14 : ~halts (TM_from_str "1RB1LB_0LC0LC_0LA0RD_1RE0LC_1LF0RA_1LD0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RC_0RA0LD_1LE0RC_1RF0LA_1RD0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1] 15000%N. Qed.

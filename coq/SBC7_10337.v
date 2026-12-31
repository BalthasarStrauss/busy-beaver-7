(* SBC7_10337.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10337) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_10337_00 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RE0LD_0LB0LA_1RA0LF_0LD0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LE0RD_0RB0RA_1LA0RF_0RD0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_10337_01 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RE0LD_0LB0LA_1RA1RD_0LD0RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LE0RD_0RB0RA_1LA1LD_0RD0LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D F (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10337_02 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RE0LD_1LB0RA_1RB0RE_0LA0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LE0RD_1RB0LA_1LB0LE_0RA0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10337_03 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RE0LD_1LB0RC_1RB0RE_0LA0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LE0RD_1RB0LC_1LB0LE_0RA0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10337_04 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RE0LD_1LB0RE_1RB0RE_0LA0RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LE0RD_1RB0LE_1LB0LE_0RA0LB_0LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10337_05 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RE1RD_---0RE_1LF0RF_0LA0RF_0LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LE1LD_---0LE_1RF0LF_0RA0LF_0RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_10337_06 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RF1RD_1RA0RE_0RC---_0LA0RA_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10337_07 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RG0LD_1LE---_1RB0LF_0LC0RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LG0RD_1RE---_1LB0RF_0RC0LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10337_08 : ~halts (TM_from_str "1RB1LG_1LC0LF_1RG0LD_1LE---_1RE0LF_0LC0RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RF_1LG0RD_1RE---_1LE0RF_0RC0LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_10337_09 : ~halts (TM_from_str "1RB1LG_1LC0LG_1RD1LD_0LB0RE_1RF1RD_1LA1LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RG_1LD1RD_0RB0LE_1LF1LD_1RA1RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10337_10 : ~halts (TM_from_str "1RB1LG_1LC0RA_---1RD_1RB0RE_0LF0RF_1LA0RC_1RF0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10337_11 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LC0LD_1LE0RF_1LF1LC_1RB0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RC0RD_1RE0LF_1RF1RC_1LB0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10337_12 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LC0LD_1LE1RC_1RB0LF_1LD1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RC0RD_1RE1LC_1LB0RF_1RD1RG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10337_13 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LD0LC_1LE0LA_0RF0LG_1LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RD0RC_1RE0RA_0LF0RG_1RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_10337_14 : ~halts (TM_from_str "1RB1LG_1LC0RA_0LD0LC_1LE0LA_0RF0RF_1LA1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_0RD0RC_1RE0RA_0LF0LF_1RA1LG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [0;1;1;0] [0;1;0;1] [0;1] [0;0] 15000%N. Qed.

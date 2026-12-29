(* SBC7_5114.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5114) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_5114_00 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD0LD_1LE1RA_1RF0LF_1LA1LC_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5114_01 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD0LF_1LE0RF_1LC0LE_1LE1RB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LG_1LD0RF_1RE0LF_1RC0RE_1RE1LB_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_5114_02 : ~halts (TM_from_str "1RB0RC_0LA0RG_1RD1RG_1LE1RA_0LF0LE_1LA1LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5114_03 : ~halts (TM_from_str "1RB0RC_0LA1LA_0LD0RE_1RE0LG_0RF---_1LC1RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5114_04 : ~halts (TM_from_str "1RB0RC_0LA1LA_0LD0RG_1RE0LE_0RF0LB_1LC1RA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_5114_05 : ~halts (TM_from_str "1RB0RC_0LA1LA_0RD1LG_1RE0LE_0LF0RG_1LD1RF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5114_06 : ~halts (TM_from_str "1RB0RC_0LA1LA_1LD1RG_0LE---_0LF0LD_1LA1LC_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1RD1LG_0RE---_0RF0RD_1RA1RC_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5114_07 : ~halts (TM_from_str "1RB0RC_0LA1LA_1LD1RG_0LE---_0LF0LD_1LA1LC_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1RD1LG_0RE---_0RF0RD_1RA1RC_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5114_08 : ~halts (TM_from_str "1RB0RC_0LA1LA_1LD1RG_0LE---_0LF0LD_1RG1LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_5114_09 : ~halts (TM_from_str "1RB0RC_0LA1LA_1LD1RG_0LE---_0LF0LD_1RG1LC_0RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5114_10 : ~halts (TM_from_str "1RB0RC_0LA1LA_1LD1RG_0LE1LB_0LF0LD_1LA---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1RD1LG_0RE1RB_0RF0RD_1RA---_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5114_11 : ~halts (TM_from_str "1RB0RC_0LA1LA_1LD1RG_0LE1LB_0LF0LD_1RG---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1RD1LG_0RE1RB_0RF0RD_1LG---_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_5114_12 : ~halts (TM_from_str "1RB0RC_0LA1LA_1LD1RG_0LE1LB_1LF0LD_1RC---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1RD1LG_0RE1RB_1RF0RD_1LC---_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E A (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_5114_13 : ~halts (TM_from_str "1RB0RC_0LA1LA_1RD0RB_1LE1RA_1LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1LD0LB_1RE1LA_1RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_5114_14 : ~halts (TM_from_str "1RB0RC_0LA1LA_1RD0RC_1LE1RA_1LF0LE_1LB1LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA1RA_1LD0LC_1RE1LA_1RF0RE_1RB1RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

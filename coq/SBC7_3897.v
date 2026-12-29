(* SBC7_3897.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3897) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_3897_00 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LE_1RE1RG_1LA1RB_1LB1RB_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_3897_01 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LF_1RE---_0RF1RA_0LG0RB_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_3897_02 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LF_1RE---_1LA1RA_0LG0RB_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_3897_03 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LF_1RE---_1LC1RA_0LG0RB_1LA0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_3897_04 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD0LG_1RE0RC_1LA1RB_1LB0LC_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [1;0;0;1;0;0] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3897_05 : ~halts (TM_from_str "1RB0LF_0RC0RC_0RD1RE_0LE---_1RF0RA_1LG0RE_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3897_06 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LB1RD_1RE0RG_1LA0RC_1LA0LE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3897_07 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LB1RD_1RE0RG_1LA0RC_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3897_08 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LB1RD_1RE0RG_1LF0RC_1LA0LF_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3897_09 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RA_1RE0LG_1LF1RE_0LD1LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LA_1LE0RG_1RF1LE_0RD1RA_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3897_10 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RA_1RE1LG_1LF1RE_0LD1LA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LA_1LE1RG_1RF1LE_0RD1RA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3897_11 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RG_1LE---_0LF0LB_1LB0LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LG_1RE---_0RF0RB_1RB0RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_3897_12 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD0RG_1LE---_0LF0LB_1LB0LC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD0LG_1RE---_0RF0RB_1RB0RC_1RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3897_13 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD1RG_1LE---_1LA0RA_0LD0LD_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD1LG_1RE---_1RA0LA_0RD0RD_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3897_14 : ~halts (TM_from_str "1RB0LF_0RC0RC_1LD1RG_1LE---_1LA0RA_0LD0RA_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LC_1RD1LG_1RE---_1RA0LA_0RD0LA_0RE1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

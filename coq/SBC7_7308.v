(* SBC7_7308.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7308) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_7308_00 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RE0RD_0RE1RD_1LF1RB_0LA---_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7308_01 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RG0RD_0RE1RD_1LF1LB_1LA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_0LG0LD_0LE1LD_1RF1RB_1RA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7308_02 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LA0RD_0RE1RD_0LF1LB_0RB---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RA0LD_0LE1LD_0RF1RB_0LB---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7308_03 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LA0RD_0RE1RD_1LF1LB_1LA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RA0LD_0LE1LD_1RF1RB_1RA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111000 d1=111001 d1a=- *)
Lemma sbc7_7308_04 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LF1RD_0LA0RE_0RC0RB_0LD0LF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1RF1LD_0RA0LE_0LC0LB_0RD0RF_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7308_05 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RA0LD_1RE0LF_0RC0LB_1LC---_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_7308_06 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RA0LD_1RE0LF_0RC0LF_1LC---_0RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7308_07 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RB0RD_0RE1RD_1LF1LB_1LA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1LB0LD_0LE1LD_1RF1RB_1RA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7308_08 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RC0RD_0RE1RD_1LF1LB_1LA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1LC0LD_0LE1LD_1RF1RB_1RA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_7308_09 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RD0RD_0RE1RD_1LF1LB_1LA---_1LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1LD0LD_0LE1LD_1RF1RB_1RA---_1RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7308_10 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RD1LD_0LB0RE_1RF1RD_1LA1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1LD1RD_0RB0LE_1LF1LD_1RA1RD_0LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7308_11 : ~halts (TM_from_str "1RB1LB_1LC0LG_1RD1LD_0LB0RE_1RF1RD_1LA1LD_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0RG_1LD1RD_0RB0LE_1LF1LD_1RA1RD_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7308_12 : ~halts (TM_from_str "1RB1LB_1LC0RA_0LF0LD_1RE0RB_0RD1LG_0LE0LC_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0RF0RD_1LE0LB_0LD1RG_0RE0RC_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7308_13 : ~halts (TM_from_str "1RB1LB_1LC0RA_0LF0LD_1RE0RB_0RD1LG_0LE0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0RF0RD_1LE0LB_0LD1RG_0RE0RC_1LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7308_14 : ~halts (TM_from_str "1RB1LB_1LC0RA_0RF0RD_---1RE_1LB0RA_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1RC0LA_0LF0LD_---1LE_1RB0LA_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

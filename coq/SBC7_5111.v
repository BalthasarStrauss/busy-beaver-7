(* SBC7_5111.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5111) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_5111_00 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD0RG_1LE0RA_1LF0RF_0LA1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD0LG_1RE0LA_1RF0LF_0RA1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_5111_01 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD1LE_1LC0RG_0LF0RC_1RC0LB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F C A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=010101 d1a=- *)
Lemma sbc7_5111_02 : ~halts (TM_from_str "1RB0RC_0LA0RE_1RD1LE_1LE0RA_1LG0LF_1LE---_0LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LE_1LD1RE_1RE0LA_1RG0RF_1RE---_0RA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_5111_03 : ~halts (TM_from_str "1RB0RC_0LA0RF_0LD---_1LE0LD_1RB0LF_1LD1RG_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_0RD---_1RE0RD_1LB0RF_1RD1LG_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5111_04 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_0LE1LB_1RF0LG_1RD1RA_0RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5111_05 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_0LE1LB_1RF0LG_1RD1RA_0RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_5111_06 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_0LE1LB_1RF0LG_1RD1RA_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5111_07 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_0LE1RE_1RF1LG_1RD1RA_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5111_08 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_0LE1RE_1RF1LG_1RD1RA_1LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5111_09 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_1LE0LB_0LF0LD_1RG1LA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD---_1RE0RB_0RF0RD_1LG1RA_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5111_10 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_1LE0LB_1LA0LD_1RG1LA_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD---_1RE0RB_1RA0RD_1LG1RA_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_5111_11 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_1LE0LB_1LA0LD_1RG1LA_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD---_1RE0RB_1RA0RD_1LG1RA_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_5111_12 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_1LE0LB_1LA0LD_1RG1LG_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD---_1RE0RB_1RA0RD_1LG1RG_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=001010 d1a=- *)
Lemma sbc7_5111_13 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_1LE0LB_1LA0LD_1RG1LG_1RB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA0LF_1RD---_1RE0RB_1RA0RD_1LG1RG_1LB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B D (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5111_14 : ~halts (TM_from_str "1RB0RC_0LA0RF_1LD---_1LE0RA_1RE0LF_0RD1LG_1RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

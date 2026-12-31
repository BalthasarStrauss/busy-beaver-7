(* SBC7_15731.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15731) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15731_00 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD0LA_1RE0LA_1LA0LF_0RE1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0RD0RA_1LE0RA_1RA0RF_0LE1RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15731_01 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD0LA_1RE0LA_1LA0LF_0RF1LE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0RD0RA_1LE0RA_1RA0RF_0LF1RE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15731_02 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD1RA_0RE0RF_1LD1LF_0LA0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15731_03 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD1RA_0RE0RF_1LF0LB_0LA0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15731_04 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD1RA_0RE0RF_1LF0LD_0LA0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15731_05 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD1RA_0RE0RF_1LF0LG_0LA0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15731_06 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD1RA_0RE0RF_1LF1LF_0LA0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15731_07 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD1RA_0RE1RG_1LF0LD_0LA---_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_15731_08 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LB_1LE1RB_1LF---_0LA0LE_1LG1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RB_1RE1LB_1RF---_0RA0RE_1RG1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [0;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15731_09 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0LB_0LA0LC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0RB_0RA0RC_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C D [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15731_10 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0LB_0LA0RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0RB_0RA0LG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_15731_11 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0LE_1LE1RB_0LF0LB_0LA1LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0RE_1RE1LB_0RF0RB_0RA1RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E D [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15731_12 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RB_1LE0RG_0LF---_0LA0LE_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LB_1RE0LG_0RF---_0RA0RE_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C A F [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15731_13 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD1RB_1LE1LB_0LF0LB_0LA0LE_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD1LB_1RE1RB_0RF0RB_0RA0RE_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15731_14 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD1RB_1LE1LB_0LF0RE_0LA0LE_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD1LB_1RE1RB_0RF0LE_0RA0RE_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

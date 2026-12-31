(* SBC7_16318.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16318) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_16318_00 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_0RE0RG_0LF0RA_1LA0LD_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16318_01 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_0RE1RF_0LF0RA_1LA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16318_02 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0RA_0RG---_0LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16318_03 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LA1RF_0LD0RA_0RG---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_16318_04 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LE---_0LF0RE_1LG0LF_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LE_1RE---_0RF0LE_1RG0RF_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_16318_05 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RE_1LE---_0LF0RE_1LG0LF_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LB_1LD1LE_1RE---_0RF0LE_1RG0RF_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16318_06 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RF_0RE0LD_0LF0LD_1LA0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_16318_07 : ~halts (TM_from_str "1RB1LE_1RC0RB_1RD1RG_0RE1LA_0LF0LF_1LA0LF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16318_08 : ~halts (TM_from_str "1RB1LE_1RC0RC_0RD0LE_1LE0RE_1LB0RF_0LG1LF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_0LD0RE_1RE0LE_1RB0LF_0RG1RF_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [0;1] [1] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16318_09 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LB1LD_0LA0RD_0LF0LG_1RC0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1RB1RD_0RA0LD_0RF0RG_1LC0RD_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16318_10 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LB1LD_0LA0RD_0LF0LG_1RC0LD_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1RB1RD_0RA0LD_0RF0RG_1LC0RD_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16318_11 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LB1LD_0LA0RD_0LF0LG_1RC0LD_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1RB1RD_0RA0LD_0RF0RG_1LC0RD_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16318_12 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LB1LD_0LA0RD_0LF0LG_1RC0LD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1RB1RD_0RA0LD_0RF0RG_1LC0RD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16318_13 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LB1LD_0LA0RD_0LF0LG_1RC0LD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1RB1RD_0RA0LD_0RF0RG_1LC0RD_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16318_14 : ~halts (TM_from_str "1RB1LE_1RC0RC_1LB1LD_0LA0RD_0LF1LB_1RC0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC0LC_1RB1RD_0RA0LD_0RF1RB_1LC0RG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

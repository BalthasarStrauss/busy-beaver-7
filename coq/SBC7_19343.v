(* SBC7_19343.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19343) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19343_00 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RG_1RF0LA_---1LD_1RC0RB_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19343_01 : ~halts (TM_from_str "1RB1LA_1RC0LE_1LD0RG_1RF0LA_---1LD_1RC0RB_1RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19343_02 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD---_1LA1RF_0RC0LA_0RC0RG_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [1] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19343_03 : ~halts (TM_from_str "1RB1LA_1RC0LF_1LD0RE_1RG0LE_1RG1LA_---1LD_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19343_04 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LF_0LA1LE_1LC0LE_---1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RF_0RA1RE_1RC0RE_---1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19343_05 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LF_0RA1LE_1LC0LE_---1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RF_0LA1RE_1RC0RE_---1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_19343_06 : ~halts (TM_from_str "1RB1LA_1RC0RA_1LD1LF_1RB1LE_1LC0LE_---1LG_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LA_1RD1RF_1LB1RE_1RC0RE_---1RG_1LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E G [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19343_07 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD0RE_0RA0LE_1RB1LF_0RF0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19343_08 : ~halts (TM_from_str "1RB1LA_1RC0RB_1LD1RF_0RA1LE_1RD0LC_0RE0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_19343_09 : ~halts (TM_from_str "1RB1LA_1RC0RC_1LD0RA_1LE1RA_1LG1LF_0LB---_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LC_1RD0LA_1RE1LA_1RG1RF_0RB---_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_19343_10 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1LE_1RB1RE_1LC0LF_1LG1LA_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1RE_1LB1LE_1RC0RF_1RG1RA_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_19343_11 : ~halts (TM_from_str "1RB1LA_1RC0RD_0LA1LE_1RB1RE_1LC0LF_1LG1RC_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_0RA1RE_1LB1LE_1RC0RF_1RG1LC_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=001110 d1a=001 *)
Lemma sbc7_19343_12 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LC0LA_0LE0RG_1LF---_1LG0RG_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RC0RA_0RE0LG_1RF---_1RG0LG_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;0;1] [0] [0;0;0;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] [0;0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19343_13 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD---_1RF0LE_1LG1LC_0LA0RB_1LD1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD---_1LF0RE_1RG1RC_0RA0LB_1RD1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_19343_14 : ~halts (TM_from_str "1RB1LA_1RC0RD_1LD0LF_1RG0LE_1LC0LF_0RE---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1LC0LD_1RD0RF_1LG0RE_1RC0RF_0LE---_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7_7727.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7727) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB1RF_0RG0LF_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB1LF_0LG0RF_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_01 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_0LB1RF_0RG1RB_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_0RB1LF_0LG1LB_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101011 d1=101001 d1a=- *)
Lemma sbc7_7727_02 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LE_1LB0RF_0RG1RE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RE_1RB0LF_0LG1LE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;1;1] [1;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LF_0LB1RE_0RG0LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RF_0RB1LE_0LG0RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=110 d1=111 d1a=- *)
Lemma sbc7_7727_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE0LF_1LB1LC_1RD0RG_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE0RF_1RB1RC_1LD0LG_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;1;1] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_05 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE1RB_0LB0RF_0RG0LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE1LB_0RB0LF_0LG0RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_06 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE1RB_0LB0RF_0RG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE1LB_0RB0LF_0LG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_07 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE1RB_0LB1RE_0RG0LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE1LB_0RB1LE_0LG0RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_08 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE1RB_0LB1RE_0RG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE1LB_0RB1LE_0LG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_09 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE1RE_0LB0RF_0RG0LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE1LE_0RB0LF_0LG0RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_10 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE1RE_0LB0RF_0RG0LE_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE1LE_0RB0LF_0LG0RE_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_7727_11 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0LE1RF_0LB0RF_0RG0LD_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_0RE1LF_0RB0LF_0LG0RD_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_7727_12 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_0RD1LE_1LB1RG_1RG0RB_1RC0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1111 d1a=11 *)
Lemma sbc7_7727_13 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_1LE0LD_0LF0LC_1LB0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_1RE0RD_0RF0RC_1RB0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7727_14 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD---_1LE0RE_0LF0LC_1LB0RG_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD---_1RE0LE_0RF0RC_1RB0LG_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

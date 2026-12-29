(* SBC7_6015.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6015) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_00 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_0LG1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_0RG1RC_---0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_01 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_0LG1LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_0RG1RC_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_02 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_0LG1LC_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_0RG1RC_---1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_03 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_0LG1LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_0RG1RC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_04 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_0LG1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_0RG1RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_05 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_0LG1LC_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_0RG1RC_---1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_06 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_0LG1LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_0RG1RC_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_07 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_1LG1LC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_1RG1RC_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_08 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_1LG1LC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_1RG1RC_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_09 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_1LG1LC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_1RG1RC_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_10 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_1LG1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_1RG1RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_11 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_1LG1LC_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_1RG1RC_---1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_6015_12 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LE1LD_1RA0LF_1RA0LC_1LG1LC_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LE_1RE1RD_1LA0RF_1LA0RC_1RG1RC_---1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6015_13 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LF1RD_0RA1RE_0RC0LF_0LG---_1RE0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=000111 d1a=00011 *)
Lemma sbc7_6015_14 : ~halts (TM_from_str "1RB0RE_1LC1RE_1RA0LD_0LB0LG_0RF---_0RC0LD_1LG0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [0;0;0;1;1;1] [0;0;1;0;0;1] [0;0;0;1;1] [1;1;1] 15000%N. Qed.

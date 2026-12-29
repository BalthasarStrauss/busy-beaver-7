(* SBC7_5720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_5720_00 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RA1RF_1RG0LC_0LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LA1LF_1LG0RC_0RA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_5720_01 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LA_1RG0RF_1RA0LB_0RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RA_1LG0LF_1LA0RB_0LD0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5720_02 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LC_1RF1RC_0LE0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5720_03 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LC_1RF1RC_0RA0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5720_04 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LC_1RF1RC_0RB0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5720_05 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LC_1RF1RC_1LD0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5720_06 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LC_1RF1RF_1LD0RG_0RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5720_07 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LE_1RG0RF_1RA1LB_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RE_1LG0LF_1LA1RB_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5720_08 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LE_1RG0RF_1RA1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RE_1LG0LF_1LA1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5720_09 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LG_1RG0RF_1RA1LB_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RG_1LG0LF_1LA1RB_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_5720_10 : ~halts (TM_from_str "1RB0RE_0LC---_1LD1LC_1RA0LG_1RG0RF_1RA1LB_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RD1RC_1LA0RG_1LG0LF_1LA1RB_1LB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_5720_11 : ~halts (TM_from_str "1RB0RE_0LC---_1LE0LD_0RE0LG_1RF0LC_1RG1RA_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110110 d1a=11011 *)
Lemma sbc7_5720_12 : ~halts (TM_from_str "1RB0RE_0LC---_1LE0LD_0RE0LG_1RF1LF_1RG1RA_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1;0;1;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_5720_13 : ~halts (TM_from_str "1RB0RE_0LC---_1LE0LD_1LC0RF_1RD0LG_0RA0RE_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC---_1RE0RD_1RC0LF_1LD0RG_0LA0LE_1RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5720_14 : ~halts (TM_from_str "1RB0RE_0LC---_1LE1LD_1RA0LC_1RF1LE_1RD1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

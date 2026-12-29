(* SBC7_7955.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7955) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7955_00 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LG_0LF---_0LA0LC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RG_0RF---_0RA0RC_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_7955_01 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LG_0LF---_0LA0LE_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RG_0RF---_0RA0RE_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7955_02 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LG_0LF---_0LA0LE_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RG_0RF---_0RA0RE_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7955_03 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LG_0LF---_0LA0LE_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RG_0RF---_0RA0RE_1LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_7955_04 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LG_0LF---_0LA0LE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RG_0RF---_0RA0RE_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7955_05 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1LG_0LF---_0LA1LE_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1RG_0RF---_0RA1RE_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7955_06 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LC_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RC_0LF0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7955_07 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LC_1LC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RC_1RC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=010001 d1a=- *)
Lemma sbc7_7955_08 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LC_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RC_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;1;0;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7955_09 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_0RF0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_0LF0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7955_10 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_0RF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_0LF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7955_11 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_0RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_0LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7955_12 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_0LF1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7955_13 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1RC0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_7955_14 : ~halts (TM_from_str "1RB1LD_0RC0LC_0RD0RG_1LE1RB_0LF---_0LA0LE_1LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RC_0LD0LG_1RE1LB_0RF---_0RA0RE_1RC1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7_10262.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10262) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10262_00 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LE_1LE1LA_0LF---_0LA0LC_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RE_1RE1RA_0RF---_0RA0RC_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10262_01 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LE_1LE1LA_0LF---_0LA1LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RE_1RE1RA_0RF---_0RA1RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10262_02 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LE_1LE1RB_0LF---_0LA0LC_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RE_1RE1LB_0RF---_0RA0RC_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10262_03 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LE_1LE1RB_0LF---_0LA0LC_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RE_1RE1LB_0RF---_0RA0RC_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_10262_04 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LE_1LE1RB_0LF---_0LA1LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RE_1RE1LB_0RF---_0RA1RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_10262_05 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LE_1RE1LA_0LF---_0LA1LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RE_1LE1RA_0RF---_0RA1RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_10262_06 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0LE_1RE1RB_0LF---_0LA1LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0RE_1LE1LB_0RF---_0RA1RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10262_07 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0RB_1RE1RA_0RF0LA_1LA---_0LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10262_08 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0RD_1LE1LA_0LF---_0LA0LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0LD_1RE1RA_0RF---_0RA0RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_10262_09 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0RD_1LE1LA_0LF---_0LA0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0LD_1RE1RA_0RF---_0RA0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10262_10 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0RD_1LE1RB_0LF---_0LA0LE_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0LD_1RE1LB_0RF---_0RA0RE_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10262_11 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD0RD_1LE1RB_0LF---_0LA0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD0LD_1RE1LB_0RF---_0RA0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10262_12 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD1LA_1LE1LA_0LF---_0LA0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD1RA_1RE1RA_0RF---_0RA0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10262_13 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD1LA_1LE1LB_0LF---_0LA0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD1RA_1RE1RB_0RF---_0RA0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10262_14 : ~halts (TM_from_str "1RB1LG_0RC0LG_0RD1LA_1LE1RB_0LF---_0LA0LE_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0LC0RG_0LD1RA_1RE1LB_0RF---_0RA0RE_1RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7_374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_374_00 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_0RE0LE_1LF0LE_0LG0RB_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_374_01 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_0RE1RA_1LF0LC_0LG0RB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_374_02 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_0RE1RA_1LF0LE_0LG0RB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_374_03 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_0RE1RA_1LF1RF_0LG0RB_1RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_374_04 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_1RC1RE_1LF0LC_1RC0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_374_05 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RG_1RE1RE_1LF0LC_1RC0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_374_06 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_0RE0LE_1LF1LC_0LG0RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_374_07 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_0RE1RF_1LF1LC_0LG0RF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [1;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_374_08 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_1LE0LB_0LF1LE_1RB0LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0RD1LG_1RE0RB_0RF1RE_1LB0RB_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_374_09 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_1LE0LB_0LF1LE_1RB0LB_1RE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0RD1LG_1RE0RB_0RF1RE_1LB0RB_1LE1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_374_10 : ~halts (TM_from_str "1RB---_0RC0RA_0LD1RG_1LE0LC_0LF1LE_1RB0LB_0LB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_0RD1LG_1RE0RC_0RF1RE_1LB0RB_0RB1LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_374_11 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RE_1LE0RF_0LF0LD_0LG0RE_1RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_374_12 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RF_1RE1LG_0LF0RB_1RA0LG_1LE1RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_374_13 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LC_1LF0LC_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_374_14 : ~halts (TM_from_str "1RB---_0RC0RA_0RD0RG_0LE0LC_1LF0LE_0LG0RB_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

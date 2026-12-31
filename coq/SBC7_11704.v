(* SBC7_11704.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11704) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_11704_00 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_1LC0RA_1RD0LF_1RG0RE_0LG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RE1RD_1RC0LA_1LD0RF_1LG0LE_0RG0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D E C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11704_01 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1LD_1RA1LD_0RG0RF_0RE1RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_11704_02 : ~halts (TM_from_str "1RB1RE_1LC---_1LE1RD_1RA1LD_0RG0RF_0RE1RE_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11704_03 : ~halts (TM_from_str "1RB1RE_1LC---_1LF1RD_0RE0LC_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11704_04 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_1RA0LC_1RF1RE_1LF1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_11704_05 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1LD_1RA0LC_1RF1RE_1RD1RG_0RE1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_11704_06 : ~halts (TM_from_str "1RB1RE_1LC---_1LG1RD_0RC0RE_0LF1LD_1LA1LC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1RG1LD_0LC0LE_0RF1RD_1RA1RC_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11704_07 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1LD_1RF1RG_0RC0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_11704_08 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1LD_1RF1RG_1LC0RE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11704_09 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1LF_1LD0RG_0RC1RE_1RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_11704_10 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LC1LG_1LE0RF_1RG1RF_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11704_11 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LE1LC_1RF0RG_0RA0RG_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11704_12 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LE1LC_1RF0RG_0RA1LA_0LE0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11704_13 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LE1LC_1RF1RG_0LC1LA_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_11704_14 : ~halts (TM_from_str "1RB1RE_1LC---_1RA0LD_1LE1LC_1RF1RG_0LC1RG_0RA1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

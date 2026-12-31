(* SBC7_8443.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8443) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_8443_00 : ~halts (TM_from_str "1RB1LE_0LC---_1RD1LC_0RF1LE_0RG0LC_1LB1RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8443_01 : ~halts (TM_from_str "1RB1LE_0LC---_1RD1LC_0RF1LE_0RG0LC_1LC1RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8443_02 : ~halts (TM_from_str "1RB1LE_0LC---_1RD1LC_0RF1LE_0RG0LC_1LG1RE_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 7%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8443_03 : ~halts (TM_from_str "1RB1LE_0LC---_1RD1RC_1LE0RG_1RF0LE_0LA0RC_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8443_04 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB0RG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB0LG_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8443_05 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB0RG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB0LG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8443_06 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB0LG_0RC1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8443_07 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_0LE0RA_0RF0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LE1RD_0RE0LA_0LF0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8443_08 : ~halts (TM_from_str "1RB1LE_0LC---_1RE1LD_1RA0LC_1LG1RF_1RD0RE_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_8443_09 : ~halts (TM_from_str "1RB1LE_0LC---_1RF0LD_1LE1LC_0RF1RC_1RG0RB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_8443_10 : ~halts (TM_from_str "1RB1LE_0LC---_1RF0LD_1LE1LC_0RF1RC_1RG1RF_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_8443_11 : ~halts (TM_from_str "1RB1LE_0LC---_1RF1LD_1RA0LC_1RD0RF_1LG1RE_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8443_12 : ~halts (TM_from_str "1RB1LE_0LC---_1RF1LD_1RA1RE_1RG0LC_0RD0RF_1RC1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8443_13 : ~halts (TM_from_str "1RB1LE_0LC---_1RF1RD_0LA0RC_0LF1LB_0RG0LD_1LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LF1LD_0RA0LC_0RF1RB_0LG0RD_1RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8443_14 : ~halts (TM_from_str "1RB1LE_0LC---_1RG1LD_0LE0RA_0RF0LB_1LB1RG_0RF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC---_1LG1RD_0RE0LA_0LF0RB_1RB1LG_0LF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

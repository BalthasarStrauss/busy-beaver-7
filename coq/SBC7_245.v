(* SBC7_245.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 245) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_00 : ~halts (TM_from_str "1RB---_0LC0RG_1LG1RD_1LE0LC_1RF0LD_0LD0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 7%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_01 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LD_1RF0LD_0LC0RA_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_02 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LF_1RF0LD_0LC0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_03 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LF_1RF0LD_0LC0RA_0RF0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_04 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LF_1RF0LD_0LC0RA_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_05 : ~halts (TM_from_str "1RB---_0LC0RG_1RA1RD_1LE0LF_1RF0LD_0LC0RA_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_06 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0LD_0RE0LF_1LB1RC_0RA1RE_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_07 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1LB_0RE0LB_1RF1RC_1RA1LC_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_08 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1LB_0RE0LB_1RF1RC_1RA1RB_0RD0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_245_09 : ~halts (TM_from_str "1RB---_0LC0RG_1RD1LC_1LE0RB_1RF0LF_0LD0RA_0RE1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_10 : ~halts (TM_from_str "1RB---_0LC0RG_1RE0LD_0RB0RD_1LF0LA_1RB0LE_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_245_11 : ~halts (TM_from_str "1RB---_0LC0RG_1RE1LD_1LB1RE_0RD1LF_0LB1LA_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LE1RD_1RB1LE_0LD1RF_0RB1RA_0LC0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0110 d1a=- *)
Lemma sbc7_245_12 : ~halts (TM_from_str "1RB---_0LC0RG_1RF0LD_1LE0RC_1LC0LB_0RA0RD_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LF0RD_1RE0LC_1RC0RB_0LA0LD_1RD1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_245_13 : ~halts (TM_from_str "1RB---_0LC0RG_1RF1RD_1LD1LE_0LB0LF_0RA0LD_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LG_1LF1LD_1RD1RE_0RB0RF_0LA0RD_1LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_245_14 : ~halts (TM_from_str "1RB---_0LC1LB_1RD0LB_1RE0RE_1LB1RF_1RG0RD_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7_648.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 648) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_648_00 : ~halts (TM_from_str "1RB---_1LC0RD_0RC0LD_1RE0LG_1RF1RA_1RA1RA_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_648_01 : ~halts (TM_from_str "1RB---_1LC0RD_0RC0RD_1LE1RE_0LF0RA_1LG0RD_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LC0LD_1RE1LE_0RF0LA_1RG0LD_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_648_02 : ~halts (TM_from_str "1RB---_1LC0RD_0RC0RD_1LE1RE_0LF0RA_1LG1LC_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LC0LD_1RE1LE_0RF0LA_1RG1RC_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_648_03 : ~halts (TM_from_str "1RB---_1LC0RD_0RC1LA_0RE1RD_1LE1LF_1LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LC1RA_0LE1LD_1RE1RF_1RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_648_04 : ~halts (TM_from_str "1RB---_1LC0RD_0RD0LC_1LE1RG_1LF0LE_1RB0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LD0RC_1RE1LG_1RF0RE_1LB0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_648_05 : ~halts (TM_from_str "1RB---_1LC0RD_0RD0LD_1LE1RG_1LF0RC_1RB0RC_0RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_648_06 : ~halts (TM_from_str "1RB---_1LC0RD_0RE1RD_0RF1RC_1RF0LD_0LG0RA_1LE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_648_07 : ~halts (TM_from_str "1RB---_1LC0RD_0RE1RD_0RG1LE_1RG0LF_1LE1RC_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_648_08 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0LD_0RE1LF_1LC0RA_1RE0LG_1LF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_648_09 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0LD_1RE1LF_1RB0RA_0LG0LB_0RE1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_648_10 : ~halts (TM_from_str "1RB---_1LC0RD_0RF0RD_1LE1RE_0LF0RA_1LG0RD_1LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LF0LD_1RE1LE_0RF0LA_1RG0LD_1RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;0;1;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_648_11 : ~halts (TM_from_str "1RB---_1LC0RD_0RF1LD_1LE0RF_0LC1RF_1LA0LG_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0LF1RD_1RE0LF_0RC1LF_1RA0RG_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_648_12 : ~halts (TM_from_str "1RB---_1LC0RD_0RF1RB_0LE0LF_0RB0RA_1LD1RG_1LD1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_648_13 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_0RE0LG_1LF1RA_1RF1RE_1LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_648_14 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_0RE0LG_1LF1RA_1RF1RE_1LC1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

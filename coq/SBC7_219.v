(* SBC7_219.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 219) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_219_00 : ~halts (TM_from_str "1RB---_0LC1LG_0RF0LD_0LE1RC_1RF1LB_1LD0RG_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LF0RD_0RE1LC_1LF1RB_1RD0LG_1RA1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_219_01 : ~halts (TM_from_str "1RB---_0LC1LG_0RG0LD_0LE1RE_1LF1LB_1LA0RG_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_0LG0RD_0RE1LE_1RF1RB_1RA0LG_1RD1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_219_02 : ~halts (TM_from_str "1RB---_0LC1LG_1LD0RD_1RE0LA_1LF0RD_1LB1RF_1LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RD0LD_1LE0RA_1RF0LD_1RB1LF_1RB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_219_03 : ~halts (TM_from_str "1RB---_0LC1LG_1LF1LD_1LE1RG_0LC0LB_1LA0RD_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RF1RD_1RE1LG_0RC0RB_1RA0LD_0LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_219_04 : ~halts (TM_from_str "1RB---_0LC1LG_1LF1LD_1LE1RG_0LC0LE_1LA0RD_0RD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RF1RD_1RE1LG_0RC0RE_1RA0LD_0LD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_219_05 : ~halts (TM_from_str "1RB---_0LC1LG_1LG0LD_1RA1LE_1LF1RG_0LD0LA_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1RG0RD_1LA1RE_1RF1LG_0RD0RA_0LE0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_219_06 : ~halts (TM_from_str "1RB---_0LC1LG_1RC1RD_0RE0LC_0RF0RC_1LF1RG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_219_07 : ~halts (TM_from_str "1RB---_0LC1LG_1RC1RD_0RE0RD_0RF0RC_1LF1RG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_219_08 : ~halts (TM_from_str "1RB---_0LC1LG_1RC1RD_0RE0RD_0RF0RC_1LG1RG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_219_09 : ~halts (TM_from_str "1RB---_0LC1LG_1RC1RD_0RE0RE_0RF0RC_1LF1RG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_219_10 : ~halts (TM_from_str "1RB---_0LC1LG_1RC1RD_1LC0RE_0RF0RC_1LG1RG_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_219_11 : ~halts (TM_from_str "1RB---_0LC1LG_1RD0LD_0RE1RB_1LB1RF_0RB1RA_0RG0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_219_12 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LC0RE_0RF0LF_1LB1RG_0RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_219_13 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE0LG_0RF0LB_1LB0RB_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE0RG_0LF0RB_1RB0LB_0LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_219_14 : ~halts (TM_from_str "1RB---_0LC1LG_1RE1LD_0LE1LA_0RF0LB_1LB0RB_0RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1RG_1LE1RD_0RE1RA_0LF0RB_1RB0LB_0LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

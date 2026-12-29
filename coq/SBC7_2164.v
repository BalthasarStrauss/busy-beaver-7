(* SBC7_2164.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2164) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2164_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RB---_1RB1RF_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LB---_1LB1LF_0RA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2164_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RB---_1RB1RF_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LB---_1LB1LF_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2164_02 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RB---_1RB1RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LB---_1LB1LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2164_03 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RB---_1RB1RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LB---_1LB1LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2164_04 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RF---_0RG1RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LF---_0LG1LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2164_05 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RF---_1RB1RF_0LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LF---_1LB1LF_0RA0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2164_06 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RF---_1RB1RF_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LF---_1LB1LF_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2164_07 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RF---_1RB1RF_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LF---_1LB1LF_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2164_08 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RF---_1RB1RF_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LF---_1LB1LF_0RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2164_09 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RF---_1RB1RF_0LA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LF---_1LB1LF_0RA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2164_10 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE0LG_1RF---_1RB1RF_0LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE0RG_1LF---_1LB1LF_0RA1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_2164_11 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LB_1LE1LB_1RB1LG_1RB1RE_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RB_1RE1RB_1LB1RG_1LB1LE_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2164_12 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LC_0LE0LG_0RB1LE_1RB1RE_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RC_0RE0RG_0LB1RE_1LB1LE_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_2164_13 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LC_0LE1LB_1RC---_1RC1RG_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RC_0RE1RB_1LC---_1LC1LG_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_2164_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD1LC_0LE1LB_1RC---_1RC1RG_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD1RC_0RE1RB_1LC---_1LC1LG_1LG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

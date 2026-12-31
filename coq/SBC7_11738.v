(* SBC7_11738.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11738) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11738_00 : ~halts (TM_from_str "1RB1RE_1LC0RD_0LE1RB_0LC---_1RF1LC_0RA1LG_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11738_01 : ~halts (TM_from_str "1RB1RE_1LC0RD_0LE1RB_0LC0RG_1RF1LC_0RA1LD_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_11738_02 : ~halts (TM_from_str "1RB1RE_1LC0RD_0LF1LD_1RA0LB_0RG0RD_1LE1LD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_11738_03 : ~halts (TM_from_str "1RB1RE_1LC0RD_0LF1LD_1RA0LB_0RG0RD_1RD1LD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11738_04 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RB1LA_1RG1RA_---1LF_1LA0LF_0LD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11738_05 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RB1LA_1RG1RA_---1LF_1LA0LF_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D C (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11738_06 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RF0LD_1LE0RA_1LC0RB_1RD1LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11738_07 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LC_1LC1RG_---1LF_---0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RC_1RC1LG_---1RF_---0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11738_08 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LC_1LC1RG_---1LF_0LD0RE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RC_1RC1LG_---1RF_0RD0LE_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11738_09 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LC_1LC1RG_---1LF_0LG0LD_0RE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RC_1RC1LG_---1RF_0RG0RD_0LE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11738_10 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LC_1LC1RG_---1LF_0RG0LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RC_1RC1LG_---1RF_0LG0RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_11738_11 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LC_1LC1RG_1RB1LF_---0LD_0LG0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RC_1RC1LG_1LB1RF_---0RD_0RG0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_11738_12 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LC_1RA0LG_1RD1RF_1LD---_0LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11738_13 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LA0LC_1RB0RD_1LG1LF_---0LE_1LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC0LD_1RA0RC_1LB0LD_1RG1RF_---0RE_1RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_11738_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_1LF0LD_0RE1LC_0LF1RA_1RA1RG_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

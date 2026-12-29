(* SBC7_3842.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3842) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3842_00 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LA0RD_1RE0LC_1LA1RB_1LD0RC_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_0RA0LD_1LE0RC_1RA1LB_1RD0LC_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3842_01 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LA0RD_1RE0LC_1LA1RB_1LD0RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_0RA0LD_1LE0RC_1RA1LB_1RD0LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3842_02 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LA0RD_1RE0LC_1LA1RB_1LD1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_0RA0LD_1LE0RC_1RA1LB_1RD1LB_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3842_03 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LG0RD_1RE1LC_1LA0RA_1LC---_0LE0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_0RG0LD_1LE1RC_1RA0LA_1RC---_0RE0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_3842_04 : ~halts (TM_from_str "1RB0LF_0LC1RG_0LG0RD_1RE1LC_1LA0RA_1LC---_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_0RG0LD_1LE1RC_1RA0LA_1RC---_0RE1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_3842_05 : ~halts (TM_from_str "1RB0LF_0LC1RG_0RA1LD_0RE0RB_1LC1LE_1LB---_0RD0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_3842_06 : ~halts (TM_from_str "1RB0LF_0LC1RG_1LC1RD_0RB1RE_1LA---_1LG1LA_1RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3842_07 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RA1LD_1LE0RB_0RE0RA_1LB---_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_3842_08 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RA1LD_1LE0RB_0RF0RA_1LB0RA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_3842_09 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE0RD_0RB0LB_1LA---_1LA1LC_1RD1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_3842_10 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE0RD_0RB0LB_1LA---_1LA1LC_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3842_11 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE0RD_0RB1LA_1LF---_1RD1LF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_3842_12 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1LD_1LB1RE_0RD1LA_0RE---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE1RD_1RB1LE_0LD1RA_0LE---_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3842_13 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1LD_1LB1RE_0RD1LA_0RE---_0LG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE1RD_1RB1LE_0LD1RA_0LE---_0RG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3842_14 : ~halts (TM_from_str "1RB0LF_0LC1RG_1RE1LD_1LB1RE_0RD1LA_0RE0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1LG_1LE1RD_1RB1LE_0LD1RA_0LE0RB_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

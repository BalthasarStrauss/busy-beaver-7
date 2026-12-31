(* SBC7_10360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10360_00 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD1LD_0LE0LF_1LA0RA_0LC0RF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LD1RD_0RE0RF_1RA0LA_0RC0LF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10360_01 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD1LD_0LE0LF_1LA0RA_0LC1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LD1RD_0RE0RF_1RA0LA_0RC1LD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10360_02 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD1LD_0LE0LF_1LA0RA_0LC1RD_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LD1RD_0RE0RF_1RA0LA_0RC1LD_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10360_03 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD1LD_0LE0LF_1LA0RB_0LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LD1RD_0RE0RF_1RA0LB_0RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10360_04 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD1LD_0LE0LF_1LA0RB_0LC0RA_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LD1RD_0RE0RF_1RA0LB_0RC0LA_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_10360_05 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RD1LD_0LE0LF_1LA1RG_0LC0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LD1RD_0RE0RF_1RA1LG_0RC0LA_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C E F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_10360_06 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LB0RC_0LA0RF_1RB1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE0RD_1RB0LC_0RA0LF_1LB1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_10360_07 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LB1RG_0LA0RF_1RB1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LC_1LE0RD_1RB1LG_0RA0LF_1LB1LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10360_08 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC0LF_1RD1RA_0RA1RF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10360_09 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC1RF_0LE1RA_0RA---_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10360_10 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC1RF_0LE1RA_0RA0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10360_11 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC1RF_0LE1RA_0RA0LD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10360_12 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC1RF_0LE1RA_1LD0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10360_13 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC1RF_0LF1LD_0RA1RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_10360_14 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RE0LD_1LC1RF_1LD1RA_0RA1RB_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7_1645.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1645) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1645_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_0LE0RA_1LF---_1RD0LE_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1645_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_0LE0RA_1LF---_1RD0LE_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1645_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_0LE0RA_1LF---_1RD0LG_0RD0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1645_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_0LE0RA_1LF---_1RD0LG_0RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1645_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_0LE0RA_1LF---_1RD0LG_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1645_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_1LE0RA_1RF---_1RD0LG_0RD1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1645_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0RA_1RE1LB_0RA0RF_---0RG_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0LA_1LE1RB_0LA0LF_---0LG_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_1645_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD1LC_1LE---_0RF0LA_0RC1LA_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1645_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE0LD_1RC---_0LF1LB_1LA0RE_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE0RD_1LC---_0RF1RB_1RA0LE_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1645_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE0LD_1RC---_0LF1LB_1LA0RG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE0RD_1LC---_0RF1RB_1RA0LG_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1645_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE0LD_1RC---_0LF1LB_1LA0RG_0RF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE0RD_1LC---_0RF1RB_1RA0LG_0LF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1645_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE0LD_1RC---_0LF1LB_1LA1LA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE0RD_1LC---_0RF1RB_1RA1RA_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=110 d1a=11 *)
Lemma sbc7_1645_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE0LD_1RC---_0LF1LB_1LA1LG_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE0RD_1LC---_0RF1RB_1RA1RG_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B E C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [1;1;0] [1;0;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_1645_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE0LD_1RC---_0LF1LB_1RE1LA_0RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE0RD_1LC---_0RF1RB_1LE1RA_0LB0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A B D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1645_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1LD_0RA1RF_1RD1LE_0LB0RD_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

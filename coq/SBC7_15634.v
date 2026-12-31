(* SBC7_15634.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15634) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15634_00 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RG1LD_0LE1RE_0RF0LB_1LB0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_1LG1RD_0RE1LE_0LF0RB_1RB0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_15634_01 : ~halts (TM_from_str "1RB1LC_1LC0RC_1RG1LD_0LE1RE_1RF0LB_1LA1RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LC_1LG1RD_0RE1LE_1LF0RB_1RA1LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_15634_02 : ~halts (TM_from_str "1RB1LC_1LC0RD_0LF0LD_1RE---_0RA0LB_0LG1LA_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_0RF0RD_1LE---_0LA0RB_0RG1RA_0RA0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C F [1] [1] [0;0;1] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15634_03 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD0LD_1LE1RF_0LF---_0RG1LG_1LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15634_04 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RD1RB_1RE0LE_1LA0RF_0RB0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15634_05 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RF1RB_1RE0RG_1LA0RF_0RB0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15634_06 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RF1RB_1RE1RG_1LA0RF_0RB0LE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15634_07 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RF1RB_1RE1RG_1LA0RF_0RB0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15634_08 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RF1RD_1RG0LE_---1RC_0RB0LG_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15634_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_0RF1RD_1RG0LE_---1RC_0RB0LG_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15634_10 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LE0RD_1RF0LC_0LD0LG_0RB0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RE0LD_1LF0RC_0RD0RG_0LB0LA_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15634_11 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LE0RD_1RF0LC_0LD0LG_0RB0RD_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LD_1RE0LD_1LF0RC_0RD0RG_0LB0LD_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C G [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15634_12 : ~halts (TM_from_str "1RB1LC_1LC0RD_1LG1RB_0RE1RA_1RF0LB_1RC1LF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15634_13 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RD0LC_0LA0RE_1RF0LD_1RA0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15634_14 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LD0RA_1RA0LA_1LE0RF_0LE1RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

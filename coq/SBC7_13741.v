(* SBC7_13741.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13741) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13741_00 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LF0RD_0RB1LE_0RF0RC_1RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13741_01 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LF1RA_---0RE_0LB0RG_1RG0RE_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13741_02 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LF1RA_0RB0RE_0RD---_1RG0LG_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13741_03 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LF1RA_1RE0LE_0RB---_0RG1LC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13741_04 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LG0RD_0RB1RE_0LF---_0RC0LD_1RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13741_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LG0RD_0RB1RE_1LB---_0RC0LA_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_13741_06 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RA1LC_0LE---_0LF0RF_1RG0LC_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C F [0] [0] [0;0;1] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13741_07 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LD1LD_0LE0LG_1RA---_0LF0RE_1LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RD1RD_0RE0RG_1LA---_0RF0LE_1RD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13741_08 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LE0LD_1LB0RG_1RB1RD_1RC1RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13741_09 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LE0LD_1LB0RG_1RF1RD_1RC1RF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [1] [1] [1;0] [1] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=110 d1a=- *)
Lemma sbc7_13741_10 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LE0RA_0LE0RA_1LA1LG_1LE1RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RE0LA_0RE0LA_1RA1RG_1RE1LA_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C E [1] [1] [1;1] [1] [1;0;0] [1;1;0] [1;1;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_13741_11 : ~halts (TM_from_str "1RB0LD_1LC1RF_1LE1LD_0LC0RA_1RB1LA_0LF0RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LF_1RE1RD_0RC0LA_1LB1RA_0RF0LG_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [0] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13741_12 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LE0RA_0RC---_1RF0LG_0RB0LB_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_13741_13 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LE0RA_1RC---_0LG0RF_0RB1LC_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13741_14 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

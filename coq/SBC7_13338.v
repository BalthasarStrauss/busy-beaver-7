(* SBC7_13338.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13338) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13338_00 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1RD_0LE1LD_1RE1RF_0RA0RG_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_13338_01 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1RD_1RA1LE_---0LF_0RG1LG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13338_02 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_0LF---_0RG0RF_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_0RF---_0LG0LF_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13338_03 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_0LF0LG_1RE0RA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_0RF0RG_1LE0LA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13338_04 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_1RB1LG_0RE0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_1LB1RG_0LE0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13338_05 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE1LA_1RB1LG_1LB0RE_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE1RA_1LB1RG_1RB0LE_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13338_06 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0RA_1RE1RB_0RB---_0RG1RB_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13338_07 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0RA_1RE1RB_0RB---_0RG1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13338_08 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0RA_1RE1RB_0RB0RE_1RG---_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13338_09 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD1LC_1RE1RG_1RA0RD_1RG---_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_13338_10 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LE0LD_1RC0RG_1RA1LA_0RA1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;0;0] [1;0;0;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13338_11 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LE0RD_0RA1LB_1RE1RD_---0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13338_12 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LE0RD_0RB0LB_1RD0RG_0RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13338_13 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LF0RD_0RB1LE_0RA0RC_1RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13338_14 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LG1LD_1LE0RA_1RB0RC_1RC0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

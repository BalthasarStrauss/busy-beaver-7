(* SBC7_16650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16650_00 : ~halts (TM_from_str "1RB1RB_1RC0RC_1LD0RA_1LE0LD_0LA0LF_1LC0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LC_1RD0LA_1RE0RD_0RA0RF_1RC0RG_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16650_01 : ~halts (TM_from_str "1RB1RB_1RC0RC_1LD0RA_1LE0LD_0LF0LG_1RB---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC0LC_1RD0LA_1RE0RD_0RF0RG_1LB---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16650_02 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LA0RG_1LE1RF_0LF---_0RC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16650_03 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0LC_0RG1LE_1RG0LF_1LE1RF_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_16650_04 : ~halts (TM_from_str "1RB1RB_1RC0RD_1RD0RF_0RE0LD_1LF1RA_0LG---_1RD1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D A [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=111010 d1a=1 *)
Lemma sbc7_16650_05 : ~halts (TM_from_str "1RB1RB_1RC0RE_0LD0RG_0LE1LD_1RF1LE_0RA0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [1;1;0] [0] [0;1;1;0;1;0] [1;1;1;0;1;0] [1;1;0;1;1;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=01110 d1=11110 d1a=1 *)
Lemma sbc7_16650_06 : ~halts (TM_from_str "1RB1RB_1RC0RE_0LD1LG_1RE1LD_1RA0RF_1RE0RC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [1] [0] [0;0;1;1] [0] [0;1;1;1;0] [1;1;1;1;0] [0;0;1;1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16650_07 : ~halts (TM_from_str "1RB1RB_1RC0RE_0LD1RE_1RF0LC_1LD0RG_1RA0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16650_08 : ~halts (TM_from_str "1RB1RB_1RC0RE_0LD1RE_1RF0LC_1LD1LG_1RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16650_09 : ~halts (TM_from_str "1RB1RB_1RC0RE_0LD1RE_1RF0LC_1LD1RG_1RA0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16650_10 : ~halts (TM_from_str "1RB1RB_1RC0RE_0LD1RE_1RF0LC_1LD1RG_1RA0RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16650_11 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RG0RA_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16650_12 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RG0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16650_13 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RG0RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16650_14 : ~halts (TM_from_str "1RB1RB_1RC0RE_1RD1LC_0LC0LE_0RG1LF_1RG1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

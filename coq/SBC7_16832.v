(* SBC7_16832.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16832) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16832_00 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RA_1LE---_0RB1RF_0RC0LF_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16832_01 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RB_0LE0RB_1LF1LC_0LA---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1LB_0RE0LB_1RF1RC_0RA---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_16832_02 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD---_1RE0LF_0RF1RB_1LG0LE_1LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [1] [1] [1;0;1] [1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16832_03 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD0LE_1RE0LB_1LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16832_04 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD0RF_1LE1RG_0LF0LD_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B A B [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16832_05 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD1RG_0LE0LB_1LF1RE_1RC0LE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16832_06 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD1RG_1LE0LB_1RC0LF_1LE1RD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16832_07 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD1RG_1LE0LB_1RC0LF_1LE1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16832_08 : ~halts (TM_from_str "1RB1RD_0RC0RA_0LD1RG_1LE0LB_1RC1LF_0RD1LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16832_09 : ~halts (TM_from_str "1RB1RD_0RC0RA_0RD0LF_0LE0LG_1LB---_1LC1RF_1RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16832_10 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LC0LD_1RE0LB_0LF---_0LG1LF_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16832_11 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD0RE_0LE---_1RA0LF_1LG1RD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16832_12 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RA_0RE0LB_---1RF_1LG1RF_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16832_13 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RA_0RE0LB_1LG1RF_1LG---_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10010 d1=00010 d1a=- *)
Lemma sbc7_16832_14 : ~halts (TM_from_str "1RB1RD_0RC0RA_1LD1RE_0RC0LG_1LF0RB_1LC0LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [0] [0] [1;0;0;1;0] [0;0;0;1;0] [0;1;1;1;0] (@nil Sym) [1;0;0;1;0] 15000%N. Qed.

(* SBC7_20144.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20144) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_00 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD1RE_1LE0LG_0LB0LF_1LD---_0LE1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD1LE_1RE0RG_0RB0RF_1RD---_0RE1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110010 d1=010010 d1a=- *)
Lemma sbc7_20144_01 : ~halts (TM_from_str "1RB1RD_0RC0RB_0LD0RG_0LE0LF_0RA0RF_1LC---_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [1] [0] [0;0;1] [0] [1;1;0;0;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_02 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_0LB---_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_03 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_0LB0RA_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20144_04 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_0LB0RC_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20144_05 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_0LB0RF_1RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_06 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_0LB0RF_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_20144_07 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_0LB0RF_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_08 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG0LF_0LB1LD_1RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_20144_09 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG1LF_0RF0LC_0RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_10 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG1LF_0RF0LC_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_11 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE---_1LG1RF_0LF0LC_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_12 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0LC_1LG1LF_0RD---_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_13 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_0LE0LG_0RF1LE_1RC0LC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20144_14 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD0RA_1LE---_0RF1RF_1RC0LG_1LF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

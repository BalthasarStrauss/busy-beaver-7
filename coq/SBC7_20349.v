(* SBC7_20349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20349_00 : ~halts (TM_from_str "1RB1RG_0LC0RA_1RE0LD_1LC1RF_---1RA_1LC0RC_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_20349_01 : ~halts (TM_from_str "1RB1RG_0LC0RB_0RG1RD_0LE---_1LA0LF_1LE1RE_1RF0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F G [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=1 *)
Lemma sbc7_20349_02 : ~halts (TM_from_str "1RB1RG_0LC0RC_0LA1RD_1RE0RD_1LF0RA_---0LG_1LF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G E B [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20349_03 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RE1RD_1RE0LF_1LD0RA_1LD0LE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20349_04 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RE1RD_1RE0LF_1LD0RA_1LD0LF_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20349_05 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RE1RD_1RE0LF_1LD0RA_1LD0LF_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20349_06 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RF1LD_0LE0RA_1RC0RG_1LD1RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20349_07 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RD1LC_1RF1LE_0RA0LB_1RA---_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_20349_08 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RE1LD_1RB0LE_1LF0RA_1LC0LF_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LC_1LE1RD_1LB0RE_1RF0LA_1RC0RF_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_20349_09 : ~halts (TM_from_str "1RB1RG_0LC0RD_0LD1RD_1LE0RC_1RF0LC_---0RG_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [1;0;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20349_10 : ~halts (TM_from_str "1RB1RG_0LC0RD_0RA0LD_1RE0RF_1LF---_0RC0LG_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20349_11 : ~halts (TM_from_str "1RB1RG_0LC0RD_0RD0LD_1RE0LF_1LD0LA_1LE1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LD_0LD0RD_1LE0RF_1RD0RA_1RE1RG_0LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_20349_12 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LA0LD_1RE0RE_1LB1RF_0RB1RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F D [0] [1] [0;1] [1] [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20349_13 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LF1LD_0LE1RA_0RF1LB_1RD0LE_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20349_14 : ~halts (TM_from_str "1RB1RG_0LC0RD_1LF1LD_0LE1RA_0RF1LB_1RD0RC_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

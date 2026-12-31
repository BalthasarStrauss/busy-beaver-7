(* SBC7_13147.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13147) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13147_00 : ~halts (TM_from_str "1RB---_1LC0RC_0RG0LD_0LE1RD_1RF0LF_0RA1RG_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13147_01 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_0RD0LE_1LF1RD_1RG0LE_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13147_02 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_0RE0RA_1RD0LF_1LE1RD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13147_03 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE1RB_0RA0LF_---0LD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13147_04 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE1RB_0RA0LF_0LE0LD_1LD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13147_05 : ~halts (TM_from_str "1RB---_1LC0RC_0RG1LD_1RE1RB_0RF0LF_1RB0LD_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_13147_06 : ~halts (TM_from_str "1RB---_1LC0RC_1LD1LA_0RE1RF_0RB1RD_1LG0LF_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13147_07 : ~halts (TM_from_str "1RB---_1LC0RC_1LE0LD_1LC1RC_1RF1RB_1RB0RG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13147_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LC1LF_1RB1RA_1LG0RE_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13147_09 : ~halts (TM_from_str "1RB---_1LC0RC_1RE0RD_1RA0LB_0RF0LF_1LB1LG_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LE0LD_1LA0RB_0LF0RF_1RB1RG_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [1] [0;1;1] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13147_10 : ~halts (TM_from_str "1RB---_1LC0RC_1RF1LD_0RE1RG_0LB0LD_1RB1RA_0RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13147_11 : ~halts (TM_from_str "1RB---_1LC0RC_1RG0LD_0LE0RF_1RF0LF_0RA1RB_1LB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13147_12 : ~halts (TM_from_str "1RB---_1LC0RD_0LE0RB_0LE1LF_1RF1LG_0RB0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_0RE0LB_0RE1RF_1LF1RG_0LB0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13147_13 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LB_0LC0RA_1RG0LG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13147_14 : ~halts (TM_from_str "1RB---_1LC0RD_0LF0LD_0RE0LC_0LC0RA_1RG0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

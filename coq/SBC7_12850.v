(* SBC7_12850.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12850) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12850_00 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RG1LE_1RF0LC_0LC0RA_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12850_01 : ~halts (TM_from_str "1RB---_1LC0RG_1LF0RD_1LA1LE_0LC0RA_1RE0LC_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_12850_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LF1LD_0LE1LA_0RF0LC_1RC0RD_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RF1RD_0RE1RA_0LF0RC_1LC0LD_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12850_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LC_0LE0RA_1RA1LF_1RD0LC_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12850_04 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0RD_1LC1LE_1LF0RA_0RG1RB_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=101110 d1=101111 d1a=1 *)
Lemma sbc7_12850_05 : ~halts (TM_from_str "1RB---_1LC0RG_1RE1LD_1RE0LF_0RF1LD_1LG0RA_0LC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LE1RD_1LE0RF_0LF1RD_1RG0LA_0RC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C G [0] [0] [1;0;0] [0] [1;0;1;1;1;0] [1;0;1;1;1;1] [1;0;0;1;0;0] [1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12850_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RE1RD_0RC0LD_1LF0RA_0RG0LG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12850_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE0RF_0LB0RA_1LA0RA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12850_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LB_0LB0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12850_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LB_0LD0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12850_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LB_1LD0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12850_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LB_1LD0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12850_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_---0LB_0LB0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12850_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LB0LB_0LD0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12850_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LB0LB_0LD0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

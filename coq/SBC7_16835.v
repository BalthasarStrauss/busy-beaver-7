(* SBC7_16835.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16835) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16835_00 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE1RG_1RC0LF_0RC1LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16835_01 : ~halts (TM_from_str "1RB1RD_0RC0RB_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16835_02 : ~halts (TM_from_str "1RB1RD_0RC0RC_0LD---_0LD1LE_0LF1RG_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16835_03 : ~halts (TM_from_str "1RB1RD_0RC0RC_0LD1RG_0RE0LD_1LF---_1LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=100011 d1=111011 d1a=111 *)
Lemma sbc7_16835_04 : ~halts (TM_from_str "1RB1RD_0RC0RC_1RD0RG_1LE1LB_0LF1LD_0LA0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LC_1LD0LG_1RE1RB_0RF1RD_0RA0RE_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D E [1] [1] [0;0;1] [1] [1;0;0;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16835_05 : ~halts (TM_from_str "1RB1RD_0RC0RD_0LD---_0LD1LE_0LF1RG_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_16835_06 : ~halts (TM_from_str "1RB1RD_0RC0RD_0RD---_0LD1LE_0LF1RG_1RE1LF_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16835_07 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA0RF_1LC0LE_0RB1LD_1LA0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_1RA0LF_1RC0RE_0LB1RD_1RA0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16835_08 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD0RA_0LE0LC_0RF0LC_1RG---_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_16835_09 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD1RA_0LE1RG_0LC1LF_0LA0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16835_10 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16835_11 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD1RA_0LE1RG_1RB0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16835_12 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_16835_13 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD1RA_0LE1RG_1RF0LF_0RC1LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16835_14 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD---_0RE0LD_1LF1RG_1LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

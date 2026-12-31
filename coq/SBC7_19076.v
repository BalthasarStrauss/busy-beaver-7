(* SBC7_19076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19076_00 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1LF_0RG---_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19076_01 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1LF_0RG---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_02 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1RF_1LB1RC_0LG---_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_03 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE0LD_1LB1RC_0RE0LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_04 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE0LD_1LB1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_05 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE0LF_1LB1RC_0RE0LG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_06 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE0LF_1LB1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_07 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE0RG_1LB1RC_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_08 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0RD_0LE---_0LF---_0RG1LB_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_09 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0RD_0LE---_0LF1LF_0RG1LB_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF1RD_0LE---_---0LF_0RG1LB_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_11 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF1RD_0LE---_0LC0LF_0RG1LB_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_19076_12 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RG1RD_1LE1RB_1RF0LD_0LA1RC_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19076_13 : ~halts (TM_from_str "1RB0RF_0LC0RB_1LA0LD_1LE---_0LF0LB_1LC0RG_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LB_1RA0RD_1RE---_0RF0RB_1RC0LG_1LF1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_19076_14 : ~halts (TM_from_str "1RB0RF_0LC0RC_0RA1LD_1LE1LD_0LF0LA_1LG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LC_0LA1RD_1RE1RD_0RF0RA_1RG1LA_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A D [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

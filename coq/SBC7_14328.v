(* SBC7_14328.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14328) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14328_00 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LE0RD_1RC1LB_0RD0LF_1LA---_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LB_1RE0LD_1LC1RB_0LD0RF_1RA---_0RE1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14328_01 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LE0RD_1RC1LB_1RB0LF_1LA---_0LE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LB_1RE0LD_1LC1RB_1LB0RF_1RA---_0RE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14328_02 : ~halts (TM_from_str "1RB0LG_0LC1RB_1LE1RD_0RE0RD_1LF1RC_0LA---_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14328_03 : ~halts (TM_from_str "1RB0LG_0LC1RB_1RF0LD_1RE0RC_1LE1LF_0RA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC1LB_1LF0RD_1LE0LC_1RE1RF_0LA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14328_04 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1RE0LC_0RF0RG_0RB---_0LE1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14328_05 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1RE0LC_0RF0RG_0RB---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14328_06 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1RE0LC_0RF0RG_1LA---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14328_07 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1RE0LC_0RF0RG_1LG---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14328_08 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1RE0LC_0RF0RG_1RC---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14328_09 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1RE0LC_0RF0RG_1RG---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14328_10 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1RE0LC_1RF0RG_0LE---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14328_11 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1RE0LC_1RF0RG_1RC---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14328_12 : ~halts (TM_from_str "1RB0LG_0LC1RC_1LA0RD_1RE0LC_1RF0RG_1RG---_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G D [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14328_13 : ~halts (TM_from_str "1RB0LG_0LC1RC_1RF0LD_0LE0RC_1LA1RE_1RD1RB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14328_14 : ~halts (TM_from_str "1RB0LG_0LC1RD_0LF0RD_1RE0RB_1RC0LC_1LA1RF_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7_15639.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15639) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15639_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RG---_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15639_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RG---_1LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15639_02 : ~halts (TM_from_str "1RB1LC_1LC0RF_0RE1RD_1LA0RE_0RB0LD_1RG---_1LG1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15639_03 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LD0LC_1RE1RA_0LD0RA_0RE1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_15639_04 : ~halts (TM_from_str "1RB1LC_1LC0RF_1LG0LD_1RE1LA_1RA1RC_0RE---_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1RG0RD_1LE1RA_1LA1LC_0LE---_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15639_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RA0LD_0RE0LA_1LA0RG_1RC1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15639_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RC0LD_1LE1LA_1LC0RG_1RE---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15639_07 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF0LD_1LE0RG_1RB0LF_1LD0RA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LF0RD_1RE0LG_1LB0RF_1RD0LA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15639_08 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1RD_---0RE_0RB0LG_1RG1LD_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15639_09 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1RD_1LA0RE_0RB0LD_1RD0LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15639_10 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1RD_1LA0RE_0RB0LD_1RD1LG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15639_11 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1RD_1LA0RE_0RB1LC_1RD0LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15639_12 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1RD_1LE0RE_0RB1LC_1RD0LG_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15639_13 : ~halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1LE0LB_1RF1RA_0LE0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15639_14 : ~halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1LE0LD_1RF1RA_0LE0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

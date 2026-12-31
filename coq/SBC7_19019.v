(* SBC7_19019.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19019) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_00 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RD1RA_1RF0RF_1LG1RA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_01 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RD1RA_1RF0RF_1LG1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_02 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RD1RA_1RF0RF_1LG1RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_03 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RD1RA_1RG0RF_---1RA_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19019_04 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RE1RA_1RF0RF_1LG1RA_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_05 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RE1RA_1RF0RF_1LG1RA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_06 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RE1RA_1RF0RF_1LG1RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19019_07 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RE1RA_1RF0RG_1LC1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_08 : ~halts (TM_from_str "1RB0RE_1LB0LC_0LD1LC_1RE1RA_1RF0RG_1RA1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_09 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LF_0LA1RE_1RA0RG_1LC1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_10 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LF_0RA1RE_1RA0RG_1LC1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_11 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LF_0RD1RE_1RA0RG_1LC1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_12 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LF_1RD1RE_1RA0RG_1LC1RF_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_13 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LG_1LA1RE_1RA0RF_---1RA_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19019_14 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD0LG_1LA1RE_1RA1RF_---0LA_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

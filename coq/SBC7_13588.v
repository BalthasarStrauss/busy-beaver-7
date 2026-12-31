(* SBC7_13588.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13588) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13588_00 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RG_1RF---_1LA0LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13588_01 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_0RA1RG_1RF---_1LA0RA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_02 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1LB1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_03 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1LB1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_04 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1LB1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF0RG_0RA0RE_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF0RG_0RA0RE_0LG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_07 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF0RG_0RA0RE_1LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_08 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RF_0RA0RG_0LF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_09 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RF_0RA0RG_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_10 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_11 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RG_0RA0RE_0LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_12 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RG_0RA0RE_0LG0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_13 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RG_0RA0RE_1RC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13588_14 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1RD_1LA---_1RF1RG_0RA0RE_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

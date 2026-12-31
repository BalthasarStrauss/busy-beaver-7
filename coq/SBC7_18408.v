(* SBC7_18408.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18408) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18408_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_1RB0LC_1RF1RG_0RA0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18408_01 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LC_1RB0LC_1RF1RG_0RD0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18408_02 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LE_1RD1RA_0RF0LC_1RB0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_18408_03 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LE_1RD1RA_0RF0LC_1RB0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18408_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LF_1RB1RA_0RD0RG_1RD0LC_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18408_05 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LF_1RB1RA_0RD1RG_1RD0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18408_06 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LF_1RB1RA_0RD1RG_1RD0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18408_07 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RB0LC_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18408_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RB0LC_1RF0RG_0RD0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18408_09 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RB0LC_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18408_10 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RB_1RB0LC_1RF1RG_0RD0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18408_11 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RC_1RB0LC_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18408_12 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RC_1RB0LC_1RF0RG_0RD0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18408_13 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RC_1RB0LC_1RF1RG_0RA0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18408_14 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RC_1RB0LC_1RF1RG_0RD0RE_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7_18382.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18382) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18382_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RG_1RE1RG_1RB0RF_0RB---_0LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18382_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RG_1RE1RG_1RB0RF_0RB---_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18382_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RG_1RE1RG_1RB0RF_0RB0LB_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18382_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RG_1RE1RG_1RB0RF_0RB0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18382_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LA1RG_1RE1RG_1RB0RF_0RG---_0LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_18382_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD0RE_0RC1RF_0LF---_1LB0RG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18382_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_0RC0RE_1RF1LE_---0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E C [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18382_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LA0RE_1RF1LE_---0RG_0RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E C [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18382_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LA0RE_1RF1LE_---0RG_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E C [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_18382_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LE1RE_1RF0LB_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_18382_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1LD1LB_1LE1RE_1RF0LG_---0RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1;1;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18382_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LD_0RE0RG_1LF1RC_0LC0RB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18382_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_0RE1LG_0LA1RC_0RE0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18382_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_0RE1LG_0LA1RC_1RB0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18382_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_0RE1LG_0LA1RC_1RB0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

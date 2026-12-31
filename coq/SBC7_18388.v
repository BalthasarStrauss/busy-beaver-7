(* SBC7_18388.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18388) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18388_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0LC_0RA0RF_1RE1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0RF_0RF0RB_1RA1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA0RF_0RF0RB_1RA1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LB_0RF0RB_1RA1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LB_0RF0RB_1RA1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LB_1RF0RB_1RA1LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LB_1RF0RB_1RA1LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LD_0RF0RB_1RA1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LD_0RF0RB_1RA1LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LD_1RF0RB_1RA1LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18388_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_1LA1LD_1RF0RB_1RA1LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18388_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LC_0RA0RF_1RE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18388_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RA_1LA0LG_0RA0RF_1RE1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18388_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RE_1LA0LC_0RA0RF_1RE0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18388_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0RG_1LA0LC_0RA0RF_1RE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

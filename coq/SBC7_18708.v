(* SBC7_18708.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18708) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18708_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1LA_1RG1RE_0RB---_1LA1RC_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18708_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1LA_1RG1RE_0RB---_1LA1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18708_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1LD_1RE1RA_0RG1RA_1LA1LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18708_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1LD_1RE1RA_0RG1RA_1LA1LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18708_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1LD_1RE1RA_1RG1RA_1LA1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18708_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1LD_1RE1RA_1RG1RA_1LA1LB_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18708_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RA1LD_1RE1RA_1RG1RA_1LA1LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18708_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RB0LD_1RE0LF_1RB0RC_1LA1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18708_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RB1LA_1RG1RE_0LA---_1LA1RE_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18708_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RB1LA_1RG1RE_1RF---_1LA0LF_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A D C [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18708_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD0RF_0RG---_0LB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18708_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD0RG_0LG---_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18708_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD0RG_0LG---_0RB1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18708_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD0RG_1LC---_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18708_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_0RA0RE_1RD0RG_1LC---_0RG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

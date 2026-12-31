(* SBC7_18383.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18383) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18383_00 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_0RE1LG_0LF1RC_1RB0LA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18383_01 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD0LF_0RE1LG_0LF1RC_1RB0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18383_02 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_0RE1LG_0LA1RC_0LC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18383_03 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_0RE1LG_1LF1RC_0LC1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18383_04 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE0LG_1LA0RC_0RF0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18383_05 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE0LG_1LA0RC_0RF0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18383_06 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE0LG_1LA0RC_0RF0LE_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18383_07 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE0LG_1LA0RC_0RF0LE_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18383_08 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE0RD_1LA0RC_0RF0LG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18383_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE0RG_1LA0RC_0RF0LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18383_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE0RG_1LA0RC_0RF0LE_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18383_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE1LG_1LA0RC_0RF0LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18383_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE1LG_1LA0RC_0RF0LE_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18383_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE1RG_1LA0RC_0RF0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18383_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_1RD1LF_1RE1RG_1LA0RC_0RF0LE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

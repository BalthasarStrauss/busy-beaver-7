(* SBC7_18374.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18374) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_18374_00 : ~halts (TM_from_str "1RB0LC_1LA0RA_0LD0LD_1RE1LD_1RF1RG_0RE---_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [1] [1] [1;0;0] [1] [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18374_01 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD0RG_1LE1RF_0LF0RB_1RC0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18374_02 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD1LE_1LE1RF_0LF0RB_1RC1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18374_03 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LE_1RB0RE_0LF1RG_0RA1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18374_04 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LE_1RB0RE_0LF1RG_0RD1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18374_05 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LE_1RB0RF_0LF0LE_0RB1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18374_06 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LE_1RB0RF_0LF0LE_0RB1RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_18374_07 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD0LG_1RE---_0RF0RD_0LA0RC_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18374_08 : ~halts (TM_from_str "1RB0LC_1LA0RC_1RD1LE_1RB0RD_0RE0LF_1LG---_1RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F D B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18374_09 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LE_1RA1RF_1LA0LC_1RD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18374_10 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LE_1RA1RF_1LA0LG_1RD0RA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18374_11 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LE_1RA1RF_1LE0LC_1RD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18374_12 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LE_1RA1RG_0LF0LC_---1RB_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18374_13 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LE_1RA1RG_1LF0LC_---0LC_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=101101 d1a=101 *)
Lemma sbc7_18374_14 : ~halts (TM_from_str "1RB0LC_1LA0RD_0LB1LE_1RA1RG_1LF0LC_---1RC_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

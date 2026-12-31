(* SBC7_18166.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18166) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18166_00 : ~halts (TM_from_str "1RB---_0LC0LE_1RG1LD_0RD0LE_1LF0RC_1LA0LC_1RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18166_01 : ~halts (TM_from_str "1RB---_0LC0LF_0RD1LC_0RF0LE_0LF0RA_1RG1RD_1RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18166_02 : ~halts (TM_from_str "1RB---_0LC0LF_1LA0LD_1RE1LG_1RF0RE_1LC0RD_0RB1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18166_03 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1LB_1RE0RG_1LB0RF_1RD0LA_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18166_04 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1LB_1RE0RG_1LB0RF_1RD0LA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18166_05 : ~halts (TM_from_str "1RB---_0LC0LF_1LD1LB_1RE0RG_1LB0RF_1RD0LA_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18166_06 : ~halts (TM_from_str "1RB---_0LC0LF_1RE0LD_0RB1LD_1RF0RE_1LC0RG_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18166_07 : ~halts (TM_from_str "1RB---_0LC0LF_1RE0LD_1LE1LC_1RF0RB_1LC1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_18166_08 : ~halts (TM_from_str "1RB---_0LC0LF_1RE0LD_1LE1RD_1RF0RB_1LC1RG_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18166_09 : ~halts (TM_from_str "1RB---_0LC0LG_1RE0LD_0RE0RA_0LF0RG_1LC0RD_1RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18166_10 : ~halts (TM_from_str "1RB---_0LC0LG_1RE0LD_1LC1RD_0RA1RF_1RG1RB_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18166_11 : ~halts (TM_from_str "1RB---_0LC0LG_1RE0RD_1LE0RF_1RD0LB_0RC1RA_0LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [0] [1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;1;0] [0;1] [1;1;0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_18166_12 : ~halts (TM_from_str "1RB---_0LC0RA_0LC1RD_0RE1LF_1LF1RG_0LG1RB_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18166_13 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE0LB_1LC1RF_1RD0LG_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18166_14 : ~halts (TM_from_str "1RB---_0LC0RA_0LF0RD_0RE0LB_1LC1RF_1RD0LG_0RE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

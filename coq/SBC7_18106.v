(* SBC7_18106.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18106) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_18106_00 : ~halts (TM_from_str "1RB---_0LC0RG_1RD0RC_1LE0RB_1RC0LF_1LD0LA_1RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18106_01 : ~halts (TM_from_str "1RB---_0LC1LB_1RD1LB_0RE0RA_1RA1RF_0RG1RD_0LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18106_02 : ~halts (TM_from_str "1RB---_0LC1LB_1RF0RD_0LE0RF_1LB1RG_0RE0RA_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_18106_03 : ~halts (TM_from_str "1RB---_0LC1LF_1LE0LD_1RA1LC_0RF0RB_1RG1RF_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_18106_04 : ~halts (TM_from_str "1RB---_0LC1LF_1RA1RD_1RE1RB_1LD1RG_0RG0LB_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F G D [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18106_05 : ~halts (TM_from_str "1RB---_0LC1LG_1RD1LB_0RE0RG_1LA1RF_0RD0RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=0110 d1a=- *)
Lemma sbc7_18106_06 : ~halts (TM_from_str "1RB---_0LC1RC_1LF0RD_0RE1RB_1RC1RG_1LD0LB_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [0] [0] [0;0;1;0] [0;1;1;0] [0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_18106_07 : ~halts (TM_from_str "1RB---_0LC1RD_1LG1LD_0RE0LF_1RG1RA_0LC1LE_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_18106_08 : ~halts (TM_from_str "1RB---_0LC1RD_1LG1LD_0RE0LF_1RG1RA_0LC1LE_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18106_09 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_0RF0RG_1LB1RD_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_18106_10 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_0RF0RG_1LC1RD_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18106_11 : ~halts (TM_from_str "1RB---_0LC1RE_0LD1LC_1RA1RB_0RF0RG_1LG1RD_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_18106_12 : ~halts (TM_from_str "1RB---_0LC1RE_0LE1LD_1LB0LG_0RF0RG_1RA0RB_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_18106_13 : ~halts (TM_from_str "1RB---_0LC1RE_1LF1LD_1LA0RE_1RG1RC_1RF0LB_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=100111 d1=111111 d1a=111 *)
Lemma sbc7_18106_14 : ~halts (TM_from_str "1RB---_0LC1RE_1LF1LD_1LA0RE_1RG1RC_1RF0LB_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D C [0] [0] [0;1;0;1] [0] [1;0;0;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

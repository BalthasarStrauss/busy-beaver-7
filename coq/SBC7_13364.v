(* SBC7_13364.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13364) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13364_00 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LG_1RA1RC_0LC0LD_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13364_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE1LG_1RA1RC_0LC0LG_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13364_02 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1LE0LF_1RG0RC_0LG0RE_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13364_03 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1LE0LF_1RG0RC_0LG0RE_1RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13364_04 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RC_1RA1RG_1LD0LC_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13364_05 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RC_1RA1RG_1LD1LA_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13364_06 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_1RE0RE_1RA1RD_1LG0LC_1RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G D E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13364_07 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_0RE---_0RF0RD_1LG1RC_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13364_08 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_0RE1LB_0RF0RD_1RA1RC_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F E [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13364_09 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_0RE1RB_0RF0RD_1LG1RC_0LA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13364_10 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_0RE1RF_1LC0LC_1RA0RD_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_13364_11 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_0RE1RF_1LC0RB_1RA0RD_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_13364_12 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LG_0RE1RF_1LC1RB_1RA0RD_0LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13364_13 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RE_0RE0LE_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13364_14 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1RE_1RA0RC_0LF0LD_0LG1LF_1RG1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F D E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

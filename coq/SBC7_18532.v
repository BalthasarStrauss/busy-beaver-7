(* SBC7_18532.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18532) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18532_00 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RD_1RE1RG_0RF1LC_1LG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18532_01 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RD_1RE1RG_0RF1LG_1LC1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18532_02 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RE_1RE0LG_0RF---_1LC1RB_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18532_03 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RG_1RE0LB_0RF1LD_1LD1RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18532_04 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RG_1RE0LB_0RF1LD_1LG1RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18532_05 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD0RG_1RE0LE_0RF1LC_1LC1RB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18532_06 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD1RC_1RE0RB_0RF1LG_1LG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18532_07 : ~halts (TM_from_str "1RB0LE_0RC0LA_0LD1RC_1RE0RD_0RF1LG_1LG1RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18532_08 : ~halts (TM_from_str "1RB0LE_0RC0LA_0RD1RE_1LB0RF_1RD0LC_0RE0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18532_09 : ~halts (TM_from_str "1RB0LE_0RC0LA_0RD1RE_1LB0RF_1RD0LC_0RE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18532_10 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD0RG_0LA0LC_0RF0RA_0LC1RA_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B E [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18532_11 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RB_0RC1LD_0RD0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18532_12 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RB_0RC1LD_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18532_13 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RE_0RC1LD_0RD0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18532_14 : ~halts (TM_from_str "1RB0LE_0RC0LA_1LD1RF_0LA0RE_0RC1LD_0RD1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

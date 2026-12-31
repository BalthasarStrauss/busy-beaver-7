(* SBC7_16836.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16836) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16836_00 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD---_0RE0LD_1LF1RG_1LA0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16836_01 : ~halts (TM_from_str "1RB1RD_0RC0RE_0RD0LE_1LB0RG_1LF0LA_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16836_02 : ~halts (TM_from_str "1RB1RD_0RC0RE_1LD0RG_1LA1LE_1RA0RF_0LA0LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F G [1] [0] [0;1] [0] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_16836_03 : ~halts (TM_from_str "1RB1RD_0RC0RE_1RD---_1LE1RE_0LA0RF_1LG0LF_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LE_1LD---_1RE1LE_0RA0LF_1RG0RF_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16836_04 : ~halts (TM_from_str "1RB1RD_0RC0RE_1RD0LE_0LB1RB_1LF---_0LG0RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=00 d1=01 d1a=1 *)
Lemma sbc7_16836_05 : ~halts (TM_from_str "1RB1RD_0RC0RF_0LD---_1LE0LD_1LG1LA_1RA0RB_1RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F B [1] [0] [1] [0] [0;0] [0;1] [1;1] [1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16836_06 : ~halts (TM_from_str "1RB1RD_0RC0RF_0LD---_1RE0LG_0LF0RA_0RE1RG_1LD1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16836_07 : ~halts (TM_from_str "1RB1RD_0RC0RF_0RD0LB_0LE0LG_1LA1LD_1LE---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LF_0LD0RB_0RE0RG_1RA1RD_1RE---_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_16836_08 : ~halts (TM_from_str "1RB1RD_0RC0RF_0RD0RD_0LE0LG_1LA1LD_1LE---_0RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LF_0LD0LD_0RE0RG_1RA1RD_1RE---_0LA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16836_09 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_0RF0LC_1RG---_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16836_10 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16836_11 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16836_12 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16836_13 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [1] [0;1] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16836_14 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RA_0LE0LC_1RA0LC_1RG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

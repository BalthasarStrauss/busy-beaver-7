(* SBC7_20209.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20209) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20209_00 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RC_0RA1LF_1LC0RA_1LG0LG_1LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1RD1LC_0LA1RF_1RC0LA_1RG0RG_1RE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20209_01 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0LD_0LE1LD_0RG1RG_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20209_02 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RF_0LA0LE_1LC1LD_0RG0LE_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20209_03 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RG_0LE0RB_1RB0LF_0RC1LD_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20209_04 : ~halts (TM_from_str "1RB1RE_0RC---_1LD1RG_0LE0RB_1RF0LF_0RC1LD_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20209_05 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0RE_1LE0RA_1RF0LF_0LG0RB_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20209_06 : ~halts (TM_from_str "1RB1RE_0RC---_1RD0RF_1LE0RA_1RF0LF_0LG0RB_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20209_07 : ~halts (TM_from_str "1RB1RE_0RC---_1RD1RG_1LE1LG_1LF0RA_0LC1RF_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0LC---_1LD1LG_1RE1RG_1RF0LA_0RC1LF_1RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20209_08 : ~halts (TM_from_str "1RB1RE_0RC0LA_0RD---_1RE0RC_1LF1RF_1RG0LE_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C F [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_20209_09 : ~halts (TM_from_str "1RB1RE_0RC0LA_1LD0RD_1LA1RG_0RF0LE_0LC0RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [1] [0] [0;0;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20209_10 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RF_0LA0RA_0LE0LF_1RG0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20209_11 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RG_0LA0RA_0LF---_0RD0LG_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20209_12 : ~halts (TM_from_str "1RB1RE_0RC0LC_0LD1RG_0RE1RE_1LF---_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20209_13 : ~halts (TM_from_str "1RB1RE_0RC0LC_0LD1RG_0RE1RF_1LF---_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20209_14 : ~halts (TM_from_str "1RB1RE_0RC0LD_0RD0LG_1LE1RF_0LF0RB_1RC1LE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

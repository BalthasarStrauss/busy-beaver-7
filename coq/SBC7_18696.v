(* SBC7_18696.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18696) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18696_00 : ~halts (TM_from_str "1RB0LF_0RC1LA_0LD1RF_1LE---_0LA0RB_0RE0LG_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18696_01 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LB0RD_1RE0RE_1RC0RB_1LE0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18696_02 : ~halts (TM_from_str "1RB0LF_0RC1LA_1LD1RF_1LE---_0LA0RB_0RE0LG_1RD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18696_03 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0RE_1LC0RA_1RC1LA_0RE0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E A [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18696_04 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD1RF_1LE---_1LG1RA_0RE1LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18696_05 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD1RF_1RE---_0LA0RB_0RG1LE_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18696_06 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD1RF_1RE---_0LA0RC_0RG1LE_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18696_07 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RB_0LE1RA_1LD0LA_0LA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18696_08 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RB_0LE1RA_1LD0LA_0LA1LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18696_09 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RB_0LE1RA_1LD0LA_0LA1LG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18696_10 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RB_0LE1RA_1LD0LA_1RD1LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18696_11 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RB_0LE1RA_1LD0LA_1RD1LG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18696_12 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RB_0LE1RA_1LD0LA_1RD1LG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18696_13 : ~halts (TM_from_str "1RB0LF_0RC1LC_0RD0RB_0LE1RA_1LD0LA_1RD1LG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18696_14 : ~halts (TM_from_str "1RB0LF_0RC1LD_0LD1RF_1LE0RB_0RE0LA_0RD1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* BSIM7_16680.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16680) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17194206211676 ops=20943164 p=12 *)
Lemma bsim_16680_00 : halts (TM_from_str "1RB1LD_0RC1RB_1LD0RB_1LE0LF_1LA0LC_0LG1LD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20943180). vm_cast_no_check (eq_refl (Some true)). Qed.

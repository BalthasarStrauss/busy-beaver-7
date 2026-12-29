(* BSIM7_14529.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14529) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83905530007162 ops=24448133 p=10 *)
Lemma bsim_14529_00 : halts (TM_from_str "1RB0LD_0RC1RA_1RD0RE_1LE1RG_1LF0LE_1RB0LF_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24448149). vm_cast_no_check (eq_refl (Some true)). Qed.

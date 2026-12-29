(* BSIM7_12578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2386189638250 ops=40557371 p=8 *)
Lemma bsim_12578_00 : halts (TM_from_str "1RB0LA_0RC1RC_1RD0LG_1LE0RF_0LF0LD_0RA0LD_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40557387). vm_cast_no_check (eq_refl (Some true)). Qed.

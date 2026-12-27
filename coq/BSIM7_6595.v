(* BSIM7_6595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111081460090173 ops=34573943 p=12 *)
Lemma bsim_6595_00 : halts (TM_from_str "1RB1LG_1LC0RE_0LE0RD_0RB0RD_1LF0LD_1RD1LA_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34573959). vm_cast_no_check (eq_refl (Some true)). Qed.

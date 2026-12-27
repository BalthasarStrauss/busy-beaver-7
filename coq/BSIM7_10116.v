(* BSIM7_10116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22658921677 ops=29368973 p=10 *)
Lemma bsim_10116_00 : halts (TM_from_str "1RB0LD_1RC0LA_1LB0RG_1LE0RC_0LF1LC_1LC---_1RD0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29368989). vm_cast_no_check (eq_refl (Some true)). Qed.

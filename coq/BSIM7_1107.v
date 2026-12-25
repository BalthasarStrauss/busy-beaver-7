(* BSIM7_1107.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1107) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66615654601282 ops=21462937 p=12 *)
Lemma bsim_1107_00 : halts (TM_from_str "1RB0RA_1LC1LD_1LE0LD_1LC1RA_0LF---_1RG0LG_1RG1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21462953). vm_cast_no_check (eq_refl (Some true)). Qed.
